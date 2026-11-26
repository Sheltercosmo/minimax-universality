import RademacherMatrixSingularity

namespace GameUniqueness.FairTieBase
open Filter Real SymmetricEndpoint
open scoped Topology

/-- Exponential rate of an exactly zero value on the actual fair-sign square game. -/
theorem fair_tie_root :
    Tendsto (root fairSigns) atTop (𝓝 ((3+2*sqrt 2)/8)) :=
  fair_tendsto_of_singularity GameUniqueness.FairBernoulliInput.sing

end GameUniqueness.FairTieBase

#print axioms GameUniqueness.FairTieBase.fair_tie_root
