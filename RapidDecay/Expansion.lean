import RapidDecay.ExpansionOf
import RapidDecay.TaylorKernel
import RapidDecay.KernelApprox
import RapidDecay.CoefficientBound
import RapidDecay.TopPart

/-!
# The expansion of a potential at infinity

The four parts of the expansion are proved in the imported files.
-/

namespace RigidityDecay

/-- **R4d.** The expansion of a potential at infinity. -/
theorem expansion_holds (d : ℕ) (hd : 3 ≤ d) : Expansion d :=
  expansion_of d hd (TaylorKernel_holds d hd) (KernelApprox_holds d hd)
    (coefficientBound_holds d hd) (TopPart_holds d hd)

end RigidityDecay

#print axioms RigidityDecay.expansion_holds
