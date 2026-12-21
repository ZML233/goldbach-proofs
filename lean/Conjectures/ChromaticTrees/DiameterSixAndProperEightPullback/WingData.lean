module

public import Mathlib.Data.Multiset.Basic

section

public section

namespace DiameterSix.Factorization

structure WingData where
  weight : ℕ
  clusterOrders : Multiset ℕ
  nonempty : 0 < clusterOrders.card


end DiameterSix.Factorization
end
end
