/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedJSDLowerBound

/-! ### Explicit axiom audit for the 12 explicitly queried declarations in `GeneralizedJSDLowerBound` -/

-- seven specification definitions
#print axioms GeneralizedJSDLowerBound.xlogx
#print axioms GeneralizedJSDLowerBound.gjsCoord
#print axioms GeneralizedJSDLowerBound.avgPairJSCoord
#print axioms GeneralizedJSDLowerBound.gjsDist
#print axioms GeneralizedJSDLowerBound.avgPairJSDist
#print axioms GeneralizedJSDLowerBound.it01Const
#print axioms GeneralizedJSDLowerBound.IsProbChannel

-- 4 compared theorems (Challenge.lean / comparator.json)
#print axioms GeneralizedJSDLowerBound.gjs_ge_const_mul_avg_pairwise_js
#print axioms GeneralizedJSDLowerBound.it01_m2_identity
#print axioms GeneralizedJSDLowerBound.it01_coord_sharp_universal
#print axioms GeneralizedJSDLowerBound.it01_dist_sharp_universal

-- 1 public auxiliary theorem
#print axioms GeneralizedJSDLowerBound.coord_ineq_all
