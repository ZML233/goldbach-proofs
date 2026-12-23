import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.CertPart1
import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.CertPart2
import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.CertPart3
import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.CertPart4
import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.CertPart5

namespace SierksmaThirteen

def crossN (p : List Bool × List Bool) : Nat := ways 3 (p.1 ++ p.2)
def crossS (t : BitTrie Int) (p : List Bool × List Bool) : Int := pairScore t p.1 p.2

theorem certificate (singles : List (List Bool)) (crossings : List (List Bool × List Bool))
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (balance : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map (crossS t)).sum = 0) :
    576 ≤ (singles.map (ways 4)).sum + (crossings.map crossN).sum := by
  by_cases hb0 : tagCount crossings 13 ≤ 0
  ·
    by_cases hb1 : tagCount crossings 10 ≤ 0
    ·
      by_cases hb2 : tagCount crossings 6 ≤ 2
      ·
        by_cases hb3 : tagCount crossings 16 ≤ 0
        ·
          exact refute_leaf0 thirteen hs hc balance hb1 hb0 hb3
        · have hr4 : 1 ≤ tagCount crossings 16 := by omega
          by_cases hb5 : tagCount crossings 12 ≤ 0
          ·
            by_cases hb6 : tagCount crossings 9 ≤ 0
            ·
              by_cases hb7 : tagCount crossings 18 ≤ 0
              ·
                by_cases hb8 : tagCount crossings 14 ≤ 0
                ·
                  by_cases hb9 : tagCount crossings 23 ≤ 0
                  ·
                    by_cases hb10 : tagCount crossings 4 ≤ 0
                    ·
                      by_cases hb11 : tagCount crossings 21 ≤ 0
                      ·
                        by_cases hb12 : tagCount crossings 11 ≤ 0
                        ·
                          by_cases hb13 : tagCount crossings 3 ≤ 1
                          ·
                            by_cases hb14 : tagCount crossings 5 ≤ 0
                            ·
                              by_cases hb15 : tagCount crossings 2 ≤ 0
                              ·
                                by_cases hb16 : tagCount crossings 20 ≤ 0
                                ·
                                  by_cases hb17 : tagCount crossings 22 ≤ 0
                                  ·
                                    by_cases hb18 : tagCount crossings 15 ≤ 0
                                    ·
                                      by_cases hb19 : tagCount crossings 8 ≤ 0
                                      ·
                                        by_cases hb20 : tagCount crossings 7 ≤ 0
                                        ·
                                          by_cases hb21 : tagCount crossings 19 ≤ 0
                                          ·
                                            exact refute_leaf1 thirteen hs hc balance hr4 hb15 hb10 hb14 hb2 hb20 hb19 hb6 hb1 hb12 hb5 hb8 hb18 hb7 hb21 hb11 hb17 hb9
                                          · have hr22 : 1 ≤ tagCount crossings 19 := by omega
                                            exact refute_leaf2 thirteen hs hc balance hr4 hr22 hb19 hb6 hb12 hb5 hb18 hb7 hb17 hb9
                                        · have hr23 : 1 ≤ tagCount crossings 7 := by omega
                                          exact refute_leaf3 thirteen hs hc balance hr23 hr4 hb6 hb1 hb12 hb5 hb18 hb17
                                      · have hr24 : 1 ≤ tagCount crossings 8 := by omega
                                        exact refute_leaf4 thirteen hs hc balance hr24 hr4 hb6 hb12 hb5 hb7 hb11 hb17 hb9
                                    · have hr25 : 1 ≤ tagCount crossings 15 := by omega
                                      by_cases hb26 : tagCount crossings 19 ≤ 0
                                      ·
                                        exact refute_leaf5 thirteen hs hc balance hr25 hr4 hb15 hb10 hb1 hb12 hb5 hb7 hb26 hb17
                                      · have hr27 : 1 ≤ tagCount crossings 19 := by omega
                                        exact refute_leaf6 thirteen hs hc balance hr25 hr4 hr27 hb10 hb1 hb12 hb5 hb17
                                  · have hr28 : 1 ≤ tagCount crossings 22 := by omega
                                    exact refute_leaf7 thirteen hs hc balance hr4 hr28 hb10 hb1 hb12 hb8 hb11 hb9
                                · have hr29 : 1 ≤ tagCount crossings 20 := by omega
                                  exact refute_leaf8 thirteen hs hc balance hr4 hr29 hb10 hb6 hb1 hb12 hb5 hb7 hb9
                              · have hr30 : 1 ≤ tagCount crossings 2 := by omega
                                exact refute_leaf9 thirteen hs hc balance hr30 hr4 hb2 hb6 hb12 hb5 hb7 hb11 hb9
                            · have hr31 : 1 ≤ tagCount crossings 5 := by omega
                              exact refute_leaf10 thirteen hs hc balance hr31 hr4 hb6 hb12 hb5
                          · have hr32 : 2 ≤ tagCount crossings 3 := by omega
                            exact refute_leaf11 thirteen hs hc balance hr32 hr4 hb6 hb12 hb11
                        · have hr33 : 1 ≤ tagCount crossings 11 := by omega
                          exact refute_leaf12 thirteen hs hc balance hr33 hr4 hb6 hb1 hb5
                      · have hr34 : 1 ≤ tagCount crossings 21 := by omega
                        by_cases hb35 : tagCount crossings 8 ≤ 0
                        ·
                          by_cases hb36 : tagCount crossings 1 ≤ 0
                          ·
                            exact refute_leaf13 thirteen hs hc balance hr4 hr34 hb36 hb35 hb1 hb5
                          · have hr37 : 1 ≤ tagCount crossings 1 := by omega
                            exact refute_leaf14 thirteen hs hc balance hr37 hr4 hr34 hb6 hb1 hb5 hb9
                        · have hr38 : 1 ≤ tagCount crossings 8 := by omega
                          exact refute_leaf15 thirteen hs hc balance hr38 hr4 hr34 hb6 hb1 hb5 hb9
                    · have hr39 : 1 ≤ tagCount crossings 4 := by omega
                      exact refute_leaf16 thirteen hs hc balance hr39 hr4 hb6 hb1 hb5
                  · have hr40 : 1 ≤ tagCount crossings 23 := by omega
                    exact refute_leaf17 thirteen hs hc balance hr4 hr40 hb1 hb5
                · have hr41 : 1 ≤ tagCount crossings 14 := by omega
                  exact refute_leaf18 thirteen hs hc balance hr41 hr4 hb1 hb5
              · have hr42 : 1 ≤ tagCount crossings 18 := by omega
                exact refute_leaf19 thirteen hs hc balance hr4 hr42 hb6 hb1 hb5
            · have hr43 : 1 ≤ tagCount crossings 9 := by omega
              by_cases hb44 : tagCount crossings 8 ≤ 0
              ·
                by_cases hb45 : tagCount crossings 17 ≤ 0
                ·
                  exact refute_leaf20 thirteen hs hc balance hr43 hr4 hb44 hb1 hb5 hb45
                · have hr46 : 1 ≤ tagCount crossings 17 := by omega
                  exact refute_leaf21 thirteen hs hc balance hr43 hr4 hr46 hb1 hb5
              · have hr47 : 1 ≤ tagCount crossings 8 := by omega
                exact refute_leaf22 thirteen hs hc balance hr47 hr43 hr4 hb1 hb5
          · have hr48 : 1 ≤ tagCount crossings 12 := by omega
            exact refute_leaf23 thirteen hs hc balance hr48 hr4
      · have hr49 : 3 ≤ tagCount crossings 6 := by omega
        exact refute_leaf24 thirteen hs hc balance hr49
    · have hr50 : 1 ≤ tagCount crossings 10 := by omega
      exact refute_leaf25 thirteen hs hc balance hr50 hb0
  · have hr51 : 1 ≤ tagCount crossings 13 := by omega
    exact refute_leaf26 thirteen hs hc balance hr51

end SierksmaThirteen
