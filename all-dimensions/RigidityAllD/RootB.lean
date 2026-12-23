/- The continuum lemma, the weight and the localization are enough for `ContinuumSide`. -/
import RigidityAllD.StatementsB

namespace RigidityAllD

theorem rootB : RootB := fun hC hS hG hR hCut hL d hd => by
  obtain ⟨P, hA, hμ, hF⟩ := hS d hd
  exact ⟨P, hA, hG d hd P hA hμ, hR d hd P hA hF, hL hC hCut d hd P hA hF⟩

end RigidityAllD
