import Conjectures.Erdos.P114.M2665
import Conjectures.Erdos.P114.M2668
import Conjectures.Erdos.P114.M2683
section
namespace EHP.Certificates.SexticSmallThird.SmallFourth
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2213 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3328,3584⟩⟩ :=
  tree_sound _ (.branch (.branch (.outside) (.branch (.leaf ⟨3682,-1492,1971,4657,-9879⟩) (.leaf ⟨3685,-1647,1934,4767,-10100⟩) (.outside) (.leaf ⟨3670,-1625,1857,4874,-10049⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3686,-1803,1885,4880,-10307⟩) (.leaf ⟨3686,-1961,1824,5005,-10531⟩) (.leaf ⟨3671,-1776,1808,4995,-10264⟩) (.leaf ⟨3671,-1928,1746,5124,-10484⟩)) (.branch (.leaf ⟨3686,-2120,1750,5140,-10764⟩) (.leaf ⟨3690,-2277,1662,5283,-10994⟩) (.leaf ⟨3670,-2079,1672,5264,-10715⟩) (.leaf ⟨3672,-2231,1586,5414,-10949⟩)) (.branch (.leaf ⟨3656,-1748,1733,5104,-10206⟩) (.leaf ⟨3655,-1894,1672,5240,-10427⟩) (.leaf ⟨3641,-1720,1662,5208,-10139⟩) (.leaf ⟨3640,-1860,1600,5351,-10360⟩)) (.branch (.leaf ⟨3654,-2039,1598,5385,-10654⟩) (.leaf ⟨3655,-2184,1512,5541,-10888⟩) (.leaf ⟨3638,-2000,1527,5502,-10584⟩) (.leaf ⟨3637,-2138,1442,5664,-10816⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3625,-1826,1531,5459,-10287⟩) (.outside) (.outside)) (.branch (.leaf ⟨3623,-1960,1459,5616,-10508⟩) (.leaf ⟨3620,-2093,1374,5783,-10736⟩) (.leaf ⟨3608,-1921,1393,5725,-10428⟩) (.leaf ⟨3604,-2048,1310,5898,-10651⟩)) (.outside) (.branch (.outside) (.leaf ⟨3589,-2004,1248,6010,-10561⟩) (.outside) (.outside)))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box222 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3584,4096⟩⟩ :=
  tree_sound _ (.outside) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box223 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3584,4096⟩⟩ :=
  tree_sound _ (.outside) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2300 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3072,3328⟩⟩ :=
  tree_sound _ (.branch (.branch (.branch (.leaf ⟨3840,-2863,2299,4324,-9431⟩) (.leaf ⟨3847,-3069,2169,4413,-9146⟩) (.leaf ⟨3822,-2814,2194,4445,-9854⟩) (.leaf ⟨3828,-3015,2067,4541,-9593⟩)) (.branch (.leaf ⟨3852,-3262,2018,4478,-8771⟩) (.leaf ⟨3851,-2916,1081,4528,-8397⟩) (.leaf ⟨3834,-3206,1919,4605,-9184⟩) (.leaf ⟨3832,-2862,1073,4655,-8792⟩)) (.branch (.leaf ⟨3803,-2761,2092,4577,-10253⟩) (.leaf ⟨3810,-2957,1967,4677,-10003⟩) (.leaf ⟨3785,-2707,1994,4713,-10580⟩) (.leaf ⟨3791,-2896,1871,4822,-10392⟩)) (.branch (.leaf ⟨3816,-3143,1823,4744,-9596⟩) (.leaf ⟨3812,-2809,1063,4801,-9214⟩) (.leaf ⟨3797,-3077,1729,4897,-10008⟩) (.leaf ⟨3793,-2757,1052,4955,-9615⟩))) (.branch (.leaf ⟨3923,-2913,922,3715,-5020⟩) (.leaf ⟨3899,-2943,732,4187,-5982⟩) (.leaf ⟨3890,-2814,905,3602,-4991⟩) (.leaf ⟨3873,-2851,716,4170,-6095⟩)) (.branch (.branch (.leaf ⟨3767,-2655,1901,4854,-10839⟩) (.leaf ⟨3773,-2834,1778,4969,-10713⟩) (.leaf ⟨3748,-2597,1810,4999,-11032⟩) (.leaf ⟨3754,-2771,1689,5122,-10980⟩)) (.branch (.leaf ⟨3779,-3009,1639,5054,-10372⟩) (.leaf ⟨3774,-2705,1040,5119,-10000⟩) (.leaf ⟨3760,-2939,1553,5217,-10707⟩) (.leaf ⟨3755,-2654,1026,5290,-10357⟩)) (.branch (.leaf ⟨3730,-2542,1723,5145,-11146⟩) (.leaf ⟨3736,-2710,1605,5275,-11167⟩) (.leaf ⟨3712,-2487,1640,5289,-11199⟩) (.leaf ⟨3718,-2648,1524,5428,-11286⟩)) (.branch (.leaf ⟨3742,-2870,1471,5381,-10972⟩) (.leaf ⟨3735,-2603,1012,5469,-10691⟩) (.leaf ⟨3723,-2521,1098,5546,-11185⟩) (.leaf ⟨3716,-2553,997,5645,-10958⟩))) (.branch (.leaf ⟨3857,-2716,884,3494,-4971⟩) (.leaf ⟨3849,-2760,696,4154,-6170⟩) (.leaf ⟨3824,-2620,859,3392,-4960⟩) (.leaf ⟨3825,-2670,674,3396,-4745⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2301 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3072,3328⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3896,-2971,555,4046,-5181⟩) (.leaf ⟨3900,-3001,391,3902,-4495⟩) (.leaf ⟨3874,-2886,539,3923,-5155⟩) (.leaf ⟨3880,-2921,374,3730,-4456⟩)) (.branch (.leaf ⟨3911,-3035,236,3765,-3939⟩) (.leaf ⟨3930,-3073,88,3612,-3467⟩) (.leaf ⟨3893,-2959,217,3577,-3940⟩) (.leaf ⟨3914,-3000,67,3420,-3519⟩)) (.branch (.leaf ⟨3852,-2801,521,3800,-5121⟩) (.leaf ⟨3860,-2841,355,3565,-4428⟩) (.leaf ⟨3830,-2716,500,3674,-5079⟩) (.leaf ⟨3840,-2759,334,3408,-4412⟩)) (.branch (.leaf ⟨3875,-2882,196,3403,-3959⟩) (.leaf ⟨3897,-2926,44,3245,-3585⟩) (.leaf ⟨3857,-2804,175,3242,-3992⟩) (.leaf ⟨3880,-2851,20,3085,-3660⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3328,3456⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3694,-2433,1561,5431,-11204⟩) (.leaf ⟨3700,-2586,1446,5579,-11344⟩) (.leaf ⟨3677,-2380,1486,5570,-11173⟩) (.leaf ⟨3682,-2526,1373,5727,-11352⟩)) (.branch (.leaf ⟨3702,-2470,1081,5714,-11345⟩) (.leaf ⟨3697,-2504,981,5821,-11168⟩) (.leaf ⟨3682,-2420,1063,5875,-11428⟩) (.leaf ⟨3678,-2455,965,5994,-11318⟩)) (.branch (.leaf ⟨3659,-2327,1414,5704,-11119⟩) (.leaf ⟨3665,-2466,1302,5870,-11320⟩) (.leaf ⟨3642,-2275,1344,5834,-11048⟩) (.leaf ⟨3646,-2281,1121,6010,-11265⟩)) (.branch (.leaf ⟨3662,-2370,1044,6032,-11454⟩) (.leaf ⟨3662,-2407,948,6155,-11385⟩) (.leaf ⟨3642,-2322,1024,6183,-11434⟩) (.leaf ⟨3647,-2360,930,6310,-11399⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3328,3456⟩⟩ :=
  tree_sound _ (.branch (.leaf ⟨3799,-2526,831,3294,-4955⟩) (.leaf ⟨3802,-2581,649,3285,-4753⟩) (.leaf ⟨3775,-2434,800,3202,-4958⟩) (.leaf ⟨3779,-2494,622,3180,-4766⟩)) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3456,3584⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3624,-2223,1279,5960,-10967⟩) (.leaf ⟨3625,-2232,1099,6144,-11192⟩) (.leaf ⟨3607,-2173,1216,6082,-10878⟩) (.leaf ⟨3608,-2185,1076,6273,-11102⟩)) (.branch (.leaf ⟨3628,-2275,1004,6323,-11367⟩) (.leaf ⟨3633,-2314,911,6456,-11368⟩) (.leaf ⟨3614,-2228,983,6457,-11281⟩) (.leaf ⟨3620,-2268,892,6592,-11300⟩)) (.branch (.leaf ⟨3589,-2090,1145,6199,-10783⟩) (.leaf ⟨3594,-2139,1053,6395,-11001⟩) (.leaf ⟨3575,-2045,1120,6311,-10682⟩) (.leaf ⟨3581,-2093,1030,6511,-10892⟩)) (.branch (.leaf ⟨3600,-2183,962,6584,-11180⟩) (.leaf ⟨3607,-2224,873,6717,-11205⟩) (.leaf ⟨3587,-2138,941,6702,-11065⟩) (.leaf ⟨3594,-2180,853,6827,-11083⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3456,3584⟩⟩ :=
  tree_sound _ (.branch (.leaf ⟨3752,-2344,767,3114,-4966⟩) (.leaf ⟨3757,-2407,593,3082,-4785⟩) (.branch (.leaf ⟨3614,-2261,785,6673,-10834⟩) (.leaf ⟨3621,-2296,698,6297,-9885⟩) (.leaf ⟨3601,-2218,767,6755,-10707⟩) (.leaf ⟨3609,-2253,681,6305,-9720⟩)) (.branch (.leaf ⟨3630,-2328,613,5542,-8467⟩) (.leaf ⟨3639,-2359,529,4658,-7037⟩) (.leaf ⟨3617,-2286,597,5496,-8315⟩) (.leaf ⟨3626,-2720,173,4573,-6904⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2303 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3328,3584⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3808,-2631,477,3542,-5029⟩) (.leaf ⟨3820,-2678,311,3259,-4408⟩) (.leaf ⟨3787,-2547,452,3401,-4970⟩) (.leaf ⟨3800,-2597,287,3120,-4415⟩)) (.branch (.leaf ⟨3838,-2725,151,3095,-4037⟩) (.leaf ⟨3863,-2774,-4,2937,-3738⟩) (.leaf ⟨3819,-2646,127,2959,-4090⟩) (.leaf ⟨3848,-2696,-30,2802,-3820⟩)) (.branch (.leaf ⟨3766,-2464,425,3256,-4913⟩) (.leaf ⟨3779,-2516,262,2990,-4435⟩) (.leaf ⟨3742,-2848,-73,2925,-4621⟩) (.leaf ⟨3760,-2436,236,2869,-4463⟩)) (.branch (.leaf ⟨3800,-2567,102,2835,-4149⟩) (.leaf ⟨3832,-2618,-56,2678,-3903⟩) (.leaf ⟨3781,-2488,77,2720,-4211⟩) (.branch (.leaf ⟨3729,-2957,-1164,2635,-4026⟩) (.leaf ⟨3739,-2916,-1376,2548,-3911⟩) (.leaf ⟨3713,-2853,-1148,2579,-4065⟩) (.leaf ⟨3723,-2812,-1352,2493,-3955⟩)))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2310 : BoxCovered ⟨⟨-1024,-512⟩,⟨3072,3328⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3959,-3118,-53,3415,-3039⟩) (.leaf ⟨3998,-3171,-189,3157,-2634⟩) (.leaf ⟨3946,-3048,-78,3224,-3137⟩) (.leaf ⟨3988,-3103,-218,2971,-2773⟩)) (.branch (.leaf ⟨4043,-3233,-321,2829,-2254⟩) (.branch (.leaf ⟨4026,-3440,-3834,2579,-1940⟩) (.leaf ⟨4031,-3166,-4151,2360,-1774⟩) (.leaf ⟨4014,-3443,-3900,2495,-2042⟩) (.leaf ⟨4018,-3169,-4204,2282,-1883⟩)) (.leaf ⟨4035,-3167,-356,2655,-2429⟩) (.branch (.leaf ⟨3999,-3397,-3898,2415,-2141⟩) (.leaf ⟨4003,-3126,-4189,2208,-1990⟩) (.leaf ⟨3982,-3313,-3845,2339,-2239⟩) (.leaf ⟨3986,-3049,-4123,2137,-2095⟩))) (.branch (.leaf ⟨3933,-2976,-104,3050,-3242⟩) (.leaf ⟨3977,-3032,-248,2803,-2912⟩) (.leaf ⟨3920,-2902,-130,2891,-3348⟩) (.leaf ⟨3966,-2959,-279,2649,-3047⟩)) (.branch (.branch (.leaf ⟨3954,-3632,-3177,2618,-2635⟩) (.leaf ⟨3960,-3433,-3477,2449,-2481⟩) (.leaf ⟨3936,-3502,-3104,2541,-2715⟩) (.leaf ⟨3941,-3308,-3389,2376,-2568⟩)) (.branch (.leaf ⟨3964,-3205,-3760,2266,-2335⟩) (.leaf ⟨3968,-2948,-4025,2069,-2198⟩) (.leaf ⟨3946,-3097,-3672,2197,-2429⟩) (.leaf ⟨3949,-2849,-3925,2005,-2298⟩)) (.branch (.leaf ⟨3917,-3368,-3023,2468,-2793⟩) (.leaf ⟨3922,-3179,-3294,2306,-2653⟩) (.leaf ⟨3898,-3236,-2940,2398,-2870⟩) (.leaf ⟨3903,-3053,-3198,2239,-2736⟩)) (.branch (.leaf ⟨3926,-2965,-3551,2131,-2520⟩) (.leaf ⟨3929,-2726,-3792,1944,-2396⟩) (.leaf ⟨3907,-2848,-3445,2068,-2610⟩) (.leaf ⟨3910,-2617,-3674,1885,-2491⟩)))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2311 : BoxCovered ⟨⟨-512,0⟩,⟨3072,3328⟩⟩ :=
  tree_sound _ (.branch (.branch (.branch (.leaf ⟨4035,-2852,-4437,2125,-1621⟩) (.leaf ⟨4037,-2503,-4685,1874,-1483⟩) (.leaf ⟨4021,-2859,-4479,2054,-1737⟩) (.leaf ⟨4023,-2516,-4720,1811,-1605⟩)) (.branch (.leaf ⟨4038,-2121,-4891,1610,-1364⟩) (.leaf ⟨4038,-1711,-5050,1332,-1265⟩) (.leaf ⟨4024,-2144,-4923,1555,-1490⟩) (.leaf ⟨4024,-1746,-5083,1287,-1394⟩)) (.branch (.leaf ⟨4006,-2824,-4454,1986,-1851⟩) (.leaf ⟨4007,-2492,-4688,1750,-1726⟩) (.leaf ⟨3988,-2755,-4377,1921,-1963⟩) (.leaf ⟨3990,-2435,-4604,1693,-1844⟩)) (.leaf ⟨4064,-1930,-4935,1352,-1629⟩)) (.branch (.leaf ⟨4077,-1082,-5218,882,-1218⟩) (.leaf ⟨4055,-159,-5208,275,-1186⟩) (.leaf ⟨4049,-1142,-5177,826,-1482⟩) (.leaf ⟨4029,-295,-5229,271,-1421⟩)) (.branch (.branch (.leaf ⟨3970,-2666,-4269,1859,-2072⟩) (.leaf ⟨3971,-2358,-4487,1638,-1958⟩) (.leaf ⟨3951,-2577,-4158,1801,-2178⟩) (.leaf ⟨3952,-2271,-4353,1585,-2070⟩)) (.leaf ⟨4029,-1824,-4690,1264,-1873⟩) (.leaf ⟨4000,-2280,-4052,1616,-2281⟩) (.leaf ⟨3990,-1689,-4395,1185,-2104⟩)) (.branch (.leaf ⟨4014,-1108,-4938,772,-1738⟩) (.leaf ⟨3996,-344,-5036,258,-1674⟩) (.leaf ⟨3976,-1033,-4624,723,-1982⟩) (.leaf ⟨3959,-340,-4736,243,-1920⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23120 : BoxCovered ⟨⟨-1024,-768⟩,⟨3328,3456⟩⟩ :=
  tree_sound _ (.branch (.leaf ⟨3907,-2826,-158,2745,-3455⟩) (.branch (.leaf ⟨3867,-3393,-2337,2606,-3217⟩) (.leaf ⟨3874,-3263,-2601,2475,-3079⟩) (.leaf ⟨3849,-3263,-2278,2538,-3279⟩) (.leaf ⟨3856,-3136,-2531,2408,-3147⟩)) (.branch (.leaf ⟨3814,-3319,-1725,2696,-3601⟩) (.leaf ⟨3823,-3239,-1974,2590,-3469⟩) (.leaf ⟨3797,-3197,-1690,2632,-3650⟩) (.leaf ⟨3806,-3118,-1929,2526,-3525⟩)) (.branch (.leaf ⟨3831,-3138,-2221,2473,-3340⟩) (.leaf ⟨3838,-3014,-2463,2345,-3214⟩) (.leaf ⟨3814,-3018,-2166,2411,-3401⟩) (.leaf ⟨3820,-2898,-2396,2284,-3280⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23121 : BoxCovered ⟨⟨-768,-512⟩,⟨3328,3456⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3880,-3109,-2858,2331,-2946⟩) (.leaf ⟨3885,-2932,-3104,2175,-2818⟩) (.leaf ⟨3862,-2986,-2776,2267,-3020⟩) (.leaf ⟨3866,-2814,-3011,2114,-2898⟩)) (.branch (.leaf ⟨3888,-2732,-3337,2008,-2697⟩) (.leaf ⟨3891,-2510,-3556,1830,-2584⟩) (.leaf ⟨3870,-2621,-3234,1951,-2782⟩) (.leaf ⟨3872,-2407,-3442,1777,-2675⟩)) (.branch (.leaf ⟨3844,-2869,-2697,2206,-3093⟩) (.leaf ⟨3848,-2702,-2921,2056,-2976⟩) (.leaf ⟨3826,-2757,-2620,2148,-3164⟩) (.leaf ⟨3830,-2596,-2834,2001,-3053⟩)) (.leaf ⟨3930,-2366,-3183,1787,-2856⟩)) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23122 : BoxCovered ⟨⟨-1024,-768⟩,⟨3456,3584⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3781,-3079,-1656,2570,-3700⟩) (.leaf ⟨3789,-3001,-1885,2465,-3579⟩) (.leaf ⟨3764,-2967,-1622,2511,-3749⟩) (.leaf ⟨3773,-2890,-1842,2407,-3634⟩)) (.branch (.leaf ⟨3797,-2904,-2111,2351,-3461⟩) (.leaf ⟨3803,-2786,-2332,2226,-3346⟩) (.leaf ⟨3780,-2794,-2058,2294,-3520⟩) (.leaf ⟨3786,-2680,-2269,2171,-3410⟩)) (.branch (.leaf ⟨3748,-2859,-1589,2454,-3798⟩) (.leaf ⟨3756,-2783,-1799,2351,-3688⟩) (.leaf ⟨3732,-2755,-1555,2399,-3847⟩) (.leaf ⟨3740,-2681,-1757,2297,-3741⟩)) (.branch (.leaf ⟨3763,-2690,-2006,2239,-3579⟩) (.leaf ⟨3769,-2578,-2208,2118,-3473⟩) (.leaf ⟨3747,-2589,-1956,2186,-3637⟩) (.leaf ⟨3752,-2481,-2149,2067,-3535⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23123 : BoxCovered ⟨⟨-768,-512⟩,⟨3456,3584⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3808,-2650,-2546,2092,-3234⟩) (.leaf ⟨3812,-2494,-2750,1948,-3128⟩) (.leaf ⟨3791,-2547,-2474,2039,-3303⟩) (.leaf ⟨3795,-2396,-2669,1897,-3202⟩)) (.leaf ⟨3894,-2181,-2988,1691,-3020⟩) (.branch (.leaf ⟨3774,-2449,-2404,1988,-3371⟩) (.leaf ⟨3778,-2303,-2590,1849,-3274⟩) (.leaf ⟨3757,-2356,-2336,1939,-3438⟩) (.leaf ⟨3761,-2214,-2514,1803,-3345⟩)) (.leaf ⟨3860,-2013,-2806,1604,-3177⟩)) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2313 : BoxCovered ⟨⟨-512,0⟩,⟨3328,3584⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3962,-2094,-3785,1520,-2482⟩) (.leaf ⟨3952,-1549,-4096,1113,-2321⟩) (.leaf ⟨3925,-1925,-3539,1433,-2672⟩) (.leaf ⟨3915,-1423,-3820,1048,-2527⟩)) (.branch (.leaf ⟨3938,-952,-4311,679,-2210⟩) (.leaf ⟨3921,-321,-4422,228,-2154⟩) (.leaf ⟨3901,-873,-4015,639,-2426⟩) (.leaf ⟨3884,-295,-4115,215,-2375⟩)) (.branch (.leaf ⟨3889,-1773,-3311,1354,-2853⟩) (.leaf ⟨3879,-1309,-3566,989,-2720⟩) (.leaf ⟨3854,-1634,-3100,1282,-3024⟩) (.leaf ⟨3844,-1205,-3332,935,-2904⟩)) (.branch (.leaf ⟨3864,-803,-3743,602,-2629⟩) (.leaf ⟨3848,-271,-3833,202,-2582⟩) (.leaf ⟨3830,-739,-3493,569,-2821⟩) (.leaf ⟨3813,-249,-3575,191,-2779⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3584,3712⟩⟩ :=
  tree_sound _ (.branch (.branch (.outside) (.leaf ⟨3568,-2049,1006,6620,-10776⟩) (.outside) (.leaf ⟨3557,-2006,983,6718,-10649⟩)) (.branch (.leaf ⟨3575,-2095,919,6807,-10933⟩) (.leaf ⟨3581,-2136,833,6919,-10936⟩) (.leaf ⟨3563,-2052,898,6897,-10785⟩) (.leaf ⟨3570,-2094,813,6974,-10745⟩)) (.outside) (.branch (.leaf ⟨3551,-2010,876,6962,-10616⟩) (.leaf ⟨3558,-2052,793,6993,-10524⟩) (.outside) (.leaf ⟨3547,-2012,772,6951,-10250⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3584,3712⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3589,-2175,748,6794,-10521⟩) (.leaf ⟨3597,-2211,664,6269,-9505⟩) (.leaf ⟨3577,-2133,730,6790,-10288⟩) (.leaf ⟨3585,-2170,647,6182,-9239⟩)) (.branch (.leaf ⟨3606,-2574,299,5377,-8076⟩) (.leaf ⟨3611,-2638,142,4496,-6791⟩) (.leaf ⟨3592,-2499,265,5275,-7876⟩) (.leaf ⟨3596,-2559,114,4398,-6660⟩)) (.branch (.leaf ⟨3565,-2092,711,6730,-10005⟩) (.leaf ⟨3573,-2361,373,6040,-8928⟩) (.leaf ⟨3554,-2225,466,6590,-9654⟩) (.leaf ⟨3559,-2294,339,5884,-8628⟩)) (.branch (.leaf ⟨3577,-2426,234,5157,-7673⟩) (.leaf ⟨3582,-2483,87,4267,-6500⟩) (.leaf ⟨3563,-2356,204,4988,-7427⟩) (.leaf ⟨3567,-2409,62,4136,-6351⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3712,3840⟩⟩ :=
  tree_sound _ (.outside) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3712,3840⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3541,-2164,431,6415,-9297⟩) (.leaf ⟨3546,-2230,307,5662,-8279⟩) (.outside) (.outside)) (.branch (.leaf ⟨3549,-2287,176,4794,-7171⟩) (.leaf ⟨3553,-2337,38,3980,-6186⟩) (.leaf ⟨3536,-2221,150,4566,-6896⟩) (.leaf ⟨3539,-2268,17,3820,-6028⟩)) (.outside) (.branch (.outside) (.leaf ⟨3526,-2200,-4,3648,-5870⟩) (.outside) (.outside))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23210 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3584,3712⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3617,-2692,-22,3768,-5794⟩) (.leaf ⟨3632,-2735,-194,3232,-5084⟩) (.leaf ⟨3604,-2610,-45,3658,-5692⟩) (.leaf ⟨3619,-2649,-211,3148,-5044⟩)) (.branch (.leaf ⟨3648,-2766,-372,2943,-4695⟩) (.leaf ⟨3662,-2784,-556,2789,-4478⟩) (.leaf ⟨3634,-2677,-384,2879,-4694⟩) (.leaf ⟨3648,-2693,-561,2733,-4496⟩)) (.branch (.leaf ⟨3591,-2530,-67,3543,-5592⟩) (.leaf ⟨3606,-2566,-228,3066,-5008⟩) (.leaf ⟨3577,-2452,-87,3434,-5507⟩) (.leaf ⟨3592,-2486,-242,2989,-4982⟩)) (.branch (.leaf ⟨3620,-2591,-394,2818,-4697⟩) (.leaf ⟨3634,-2605,-565,2680,-4516⟩) (.leaf ⟨3607,-2508,-403,2757,-4701⟩) (.leaf ⟨3620,-2519,-568,2628,-4538⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23211 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3584,3712⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3675,-2789,-745,2690,-4332⟩) (.leaf ⟨3687,-2778,-937,2607,-4213⟩) (.leaf ⟨3660,-2695,-743,2637,-4361⟩) (.leaf ⟨3672,-2683,-928,2556,-4248⟩)) (.branch (.leaf ⟨3698,-2753,-1132,2526,-4105⟩) (.leaf ⟨3708,-2712,-1328,2440,-3999⟩) (.leaf ⟨3683,-2657,-1115,2475,-4144⟩) (.leaf ⟨3692,-2616,-1303,2389,-4043⟩)) (.branch (.leaf ⟨3646,-2605,-740,2587,-4390⟩) (.leaf ⟨3658,-2592,-918,2506,-4284⟩) (.leaf ⟨3632,-2518,-737,2538,-4420⟩) (.leaf ⟨3643,-2504,-908,2459,-4319⟩)) (.branch (.leaf ⟨3668,-2565,-1098,2426,-4184⟩) (.leaf ⟨3677,-2524,-1279,2340,-4087⟩) (.leaf ⟨3653,-2477,-1081,2379,-4224⟩) (.leaf ⟨3663,-2436,-1255,2294,-4131⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23212 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3712,3840⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3565,-2377,-106,3308,-5410⟩) (.leaf ⟨3580,-2408,-256,2907,-4953⟩) (.leaf ⟨3553,-2305,-123,3187,-5326⟩) (.leaf ⟨3567,-2333,-268,2833,-4935⟩)) (.branch (.leaf ⟨3594,-2428,-411,2699,-4709⟩) (.leaf ⟨3606,-2437,-570,2579,-4561⟩) (.leaf ⟨3581,-2351,-418,2643,-4719⟩) (.leaf ⟨3593,-2358,-571,2531,-4585⟩)) (.branch (.leaf ⟨3541,-2235,-139,3073,-5255⟩) (.leaf ⟨3555,-2261,-279,2760,-4920⟩) (.leaf ⟨3529,-2167,-153,2968,-5198⟩) (.leaf ⟨3543,-2191,-289,2692,-4912⟩)) (.branch (.leaf ⟨3568,-2276,-424,2591,-4733⟩) (.leaf ⟨3580,-2282,-572,2486,-4611⟩) (.leaf ⟨3556,-2205,-429,2540,-4749⟩) (.leaf ⟨3568,-2208,-572,2442,-4638⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23213 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3712,3840⟩⟩ :=
  tree_sound _ (.branch (.branch (.leaf ⟨3619,-2435,-733,2491,-4451⟩) (.leaf ⟨3630,-2420,-898,2413,-4355⟩) (.leaf ⟨3605,-2354,-728,2447,-4483⟩) (.leaf ⟨3616,-2338,-887,2369,-4392⟩)) (.branch (.leaf ⟨3639,-2392,-1064,2333,-4264⟩) (.leaf ⟨3648,-2351,-1231,2248,-4175⟩) (.leaf ⟨3625,-2310,-1047,2290,-4304⟩) (.leaf ⟨3634,-2269,-1207,2205,-4219⟩)) (.branch (.leaf ⟨3592,-2277,-723,2403,-4515⟩) (.leaf ⟨3602,-2260,-876,2327,-4428⟩) (.leaf ⟨3578,-2202,-717,2362,-4548⟩) (.leaf ⟨3589,-2184,-865,2286,-4465⟩)) (.branch (.leaf ⟨3611,-2231,-1030,2247,-4345⟩) (.leaf ⟨3620,-2191,-1184,2163,-4262⟩) (.leaf ⟨3598,-2156,-1013,2207,-4385⟩) (.leaf ⟨3606,-2116,-1161,2123,-4305⟩))) (by decide +kernel)
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3840,4096⟩⟩ :=
  tree_sound _ (.outside) (by decide +kernel)
end EHP.Certificates.SexticSmallThird.SmallFourth
end
section
namespace EHP.Certificates.SexticSmallThird.SmallFourth
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0022 : BoxCovered ⟨⟨-4096,-3584⟩,⟨768,1024⟩⟩ :=
  covered_branch box00220 box00221 box00222 box00223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0023 : BoxCovered ⟨⟨-3584,-3072⟩,⟨768,1024⟩⟩ :=
  covered_branch box00230 box00231 box00232 box00233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box002 : BoxCovered ⟨⟨-4096,-3072⟩,⟨512,1024⟩⟩ :=
  covered_branch box0020 box0021 box0022 box0023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨896,1024⟩⟩ :=
  covered_branch box003220 box003221 box003222 box003223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨768,1024⟩⟩ :=
  covered_branch box00320 box00321 box00322 box00323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box003 : BoxCovered ⟨⟨-3072,-2048⟩,⟨512,1024⟩⟩ :=
  covered_branch box0030 box0031 box0032 box0033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00 : BoxCovered ⟨⟨-4096,-2048⟩,⟨0,1024⟩⟩ :=
  covered_branch box000 box001 box002 box003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02003 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020030 box020031 box020032 box020033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0200 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02000 box02001 box02002 box02003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1024,1152⟩⟩ :=
  covered_branch box020100 box020101 box020102 box020103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1024,1152⟩⟩ :=
  covered_branch box020110 box020111 box020112 box020113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201230 box0201231 box0201232 box0201233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020120 box020121 box020122 box020123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1152,1216⟩⟩ :=
  covered_branch box0201310 box0201311 box0201312 box0201313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201320 box0201321 box0201322 box0201323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201330 box0201331 box0201332 box0201333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020130 box020131 box020132 box020133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02010 box02011 box02012 box02013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020212 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0202120 box0202121 box0202122 box0202123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020213 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0202130 box0202131 box0202132 box0202133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02021 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020210 box020211 box020212 box020213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020230 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0202300 box0202301 box0202302 box0202303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202313 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02023130 box02023131 box02023132 box02023133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020231 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0202310 box0202311 box0202312 box0202313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202321 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023210 box02023211 box02023212 box02023213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202323 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023230 box02023231 box02023232 box02023233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020232 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0202320 box0202321 box0202322 box0202323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202330 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023300 box02023301 box02023302 box02023303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202331 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023310 box02023311 box02023312 box02023313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202332 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023320 box02023321 box02023322 box02023323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202333 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023330 box02023331 box02023332 box02023333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020233 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0202330 box0202331 box0202332 box0202333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020230 box020231 box020232 box020233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02020 box02021 box02022 box02023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203000 box0203001 box0203002 box0203003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203010 box0203011 box0203012 box0203013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203023 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1376,1408⟩⟩ :=
  covered_branch box02030230 box02030231 box02030232 box02030233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203020 box0203021 box0203022 box0203023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203030 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1344,1376⟩⟩ :=
  covered_branch box02030300 box02030301 box02030302 box02030303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203031 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1344,1376⟩⟩ :=
  covered_branch box02030310 box02030311 box02030312 box02030313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203032 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1376,1408⟩⟩ :=
  covered_branch box02030320 box02030321 box02030322 box02030323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203030 box0203031 box0203032 box0203033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020300 box020301 box020302 box020303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203100 box0203101 box0203102 box0203103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203110 box0203111 box0203112 box0203113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203120 box0203121 box0203122 box0203123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020310 box020311 box020312 box020313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203200 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032000 box02032001 box02032002 box02032003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203201 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032010 box02032011 box02032012 box02032013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203202 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02032020 box02032021 box02032022 box02032023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203203 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02032030 box02032031 box02032032 box02032033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203200 box0203201 box0203202 box0203203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203210 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032100 box02032101 box02032102 box02032103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203210 box0203211 box0203212 box0203213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203220 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02032200 box02032201 box02032202 box02032203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0203220 box0203221 box0203222 box0203223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0203230 box0203231 box0203232 box0203233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020320 box020321 box020322 box020323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203300 box0203301 box0203302 box0203303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020330 box020331 box020332 box020333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02030 box02031 box02032 box02033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020 : BoxCovered ⟨⟨-4096,-3072⟩,⟨1024,1536⟩⟩ :=
  covered_branch box0200 box0201 box0202 box0203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1024,1152⟩⟩ :=
  covered_branch box021000 box021001 box021002 box021003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1152,1280⟩⟩ :=
  covered_branch box021020 box021021 box021022 box021023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02100 box02101 box02102 box02103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021200 box021201 box021202 box021203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021220 box021221 box021222 box021223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02120 box02121 box02122 box02123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021 : BoxCovered ⟨⟨-3072,-2048⟩,⟨1024,1536⟩⟩ :=
  covered_branch box0210 box0211 box0212 box0213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220101 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1536,1568⟩⟩ :=
  covered_branch box02201010 box02201011 box02201012 box02201013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220103 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1568,1600⟩⟩ :=
  covered_branch box02201030 box02201031 box02201032 box02201033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022010 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0220100 box0220101 box0220102 box0220103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220110 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1536,1568⟩⟩ :=
  covered_branch box02201100 box02201101 box02201102 box02201103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220112 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1568,1600⟩⟩ :=
  covered_branch box02201120 box02201121 box02201122 box02201123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022011 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0220110 box0220111 box0220112 box0220113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220121 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1600,1632⟩⟩ :=
  covered_branch box02201210 box02201211 box02201212 box02201213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022012 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0220120 box0220121 box0220122 box0220123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022013 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0220130 box0220131 box0220132 box0220133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022010 box022011 box022012 box022013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022031 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1664,1728⟩⟩ :=
  covered_branch box0220310 box0220311 box0220312 box0220313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022033 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0220330 box0220331 box0220332 box0220333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02203 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022030 box022031 box022032 box022033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02200 box02201 box02202 box02203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0221000 box0221001 box0221002 box0221003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0221010 box0221011 box0221012 box0221013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0221020 box0221021 box0221022 box0221023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02210 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022100 box022101 box022102 box022103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02211 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022110 box022111 box022112 box022113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02212 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022120 box022121 box022122 box022123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02213 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022130 box022131 box022132 box022133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02210 box02211 box02212 box02213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0222 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02220 box02221 box02222 box02223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02230 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1792,1920⟩⟩ :=
  covered_branch box022300 box022301 box022302 box022303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02231 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1792,1920⟩⟩ :=
  covered_branch box022310 box022311 box022312 box022313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02232 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1920,2048⟩⟩ :=
  covered_branch box022320 box022321 box022322 box022323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0223 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02230 box02231 box02232 box02233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022 : BoxCovered ⟨⟨-4096,-3072⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0220 box0221 box0222 box0223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0230 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02300 box02301 box02302 box02303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02310 box02311 box02312 box02313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02320 box02321 box02322 box02323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02330 box02331 box02332 box02333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023 : BoxCovered ⟨⟨-3072,-2048⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0230 box0231 box0232 box0233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02 : BoxCovered ⟨⟨-4096,-2048⟩,⟨1024,2048⟩⟩ :=
  covered_branch box020 box021 box022 box023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032 : BoxCovered ⟨⟨-2048,-1024⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0320 box0321 box0322 box0323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03 : BoxCovered ⟨⟨-2048,0⟩,⟨1024,2048⟩⟩ :=
  covered_branch box030 box031 box032 box033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0 : BoxCovered ⟨⟨-4096,0⟩,⟨0,2048⟩⟩ :=
  covered_branch box00 box01 box02 box03
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box13 : BoxCovered ⟨⟨2048,4096⟩,⟨1024,2048⟩⟩ :=
  covered_branch box130 box131 box132 box133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1 : BoxCovered ⟨⟨0,4096⟩,⟨0,2048⟩⟩ :=
  covered_branch box10 box11 box12 box13
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200100 box200101 box200102 box200103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20010 box20011 box20012 box20013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20030 box20031 box20032 box20033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2000 box2001 box2002 box2003
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20100 box20101 box20102 box20103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20110 box20111 box20112 box20113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20120 box20121 box20122 box20123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20130 box20131 box20132 box20133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2010 box2011 box2012 box2013
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20300 box20301 box20302 box20303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20310 box20311 box20312 box20313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20320 box20321 box20322 box20323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20330 box20331 box20332 box20333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2030 box2031 box2032 box2033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20 : BoxCovered ⟨⟨-4096,-2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box200 box201 box202 box203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2100 box2101 box2102 box2103
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211 : BoxCovered ⟨⟨-1024,0⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2110 box2111 box2112 box2113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2120 box2121 box2122 box2123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213 : BoxCovered ⟨⟨-1024,0⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2130 box2131 box2132 box2133
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21 : BoxCovered ⟨⟨-2048,0⟩,⟨2048,3072⟩⟩ :=
  covered_branch box210 box211 box212 box213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2211 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box22110 box22111 box22112 box22113
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2210 box2211 box2212 box2213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22 : BoxCovered ⟨⟨-4096,-2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box220 box221 box222 box223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23020 box23021 box23022 box23023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box230 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2300 box2301 box2302 box2303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2312 : BoxCovered ⟨⟨-1024,-512⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23120 box23121 box23122 box23123
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box231 : BoxCovered ⟨⟨-1024,0⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2310 box2311 box2312 box2313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23200 box23201 box23202 box23203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23210 box23211 box23212 box23213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box232 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2320 box2321 box2322 box2323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2330 : BoxCovered ⟨⟨-1024,-512⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23300 box23301 box23302 box23303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2332 : BoxCovered ⟨⟨-1024,-512⟩,⟨3840,4096⟩⟩ :=
  covered_branch box23320 box23321 box23322 box23323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box233 : BoxCovered ⟨⟨-1024,0⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2330 box2331 box2332 box2333
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23 : BoxCovered ⟨⟨-2048,0⟩,⟨3072,4096⟩⟩ :=
  covered_branch box230 box231 box232 box233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2 : BoxCovered ⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ :=
  covered_branch box20 box21 box22 box23
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302 : BoxCovered ⟨⟨0,1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3020 box3021 box3022 box3023
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box303 : BoxCovered ⟨⟨1024,2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3030 box3031 box3032 box3033
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30 : BoxCovered ⟨⟨0,2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box300 box301 box302 box303
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31 : BoxCovered ⟨⟨2048,4096⟩,⟨2048,3072⟩⟩ :=
  covered_branch box310 box311 box312 box313
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box320 : BoxCovered ⟨⟨0,1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3200 box3201 box3202 box3203
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box321 : BoxCovered ⟨⟨1024,2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3210 box3211 box3212 box3213
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3223 : BoxCovered ⟨⟨512,1024⟩,⟨3840,4096⟩⟩ :=
  covered_branch box32230 box32231 box32232 box32233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box322 : BoxCovered ⟨⟨0,1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box3220 box3221 box3222 box3223
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box323 : BoxCovered ⟨⟨1024,2048⟩,⟨3584,4096⟩⟩ :=
  covered_branch box3230 box3231 box3232 box3233
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32 : BoxCovered ⟨⟨0,2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box320 box321 box322 box323
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3 : BoxCovered ⟨⟨0,4096⟩,⟨2048,4096⟩⟩ :=
  covered_branch box30 box31 box32 box33
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem boxRoot : BoxCovered ⟨⟨-4096,4096⟩,⟨0,4096⟩⟩ :=
  covered_branch box0 box1 box2 box3
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem disk : Covered 6 caps Limit root := boxRoot
end EHP.Certificates.SexticSmallThird.SmallFourth
end
