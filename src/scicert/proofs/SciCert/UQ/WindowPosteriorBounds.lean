import SciCert.UQ.WindowPosteriorOriginals
import SciCert.UQ.CalibratedPosteriorStudyBounds

namespace SciCert.UQ.WindowPosteriorOriginals

abbrev Reconstruction.integralRows (s : Reconstruction) := s.study.integralRows
abbrev Reconstruction.registeredWeightsOK (s : Reconstruction) := s.study.registeredWeightsOK
abbrev Reconstruction.massBounds (s : Reconstruction) := s.study.massBounds
noncomputable abbrev Reconstruction.trueMass (s : Reconstruction) := s.study.trueMass
abbrev Reconstruction.conditionalSound (s : Reconstruction) := s.study.conditionalSound
abbrev Reconstruction.robustSound (s : Reconstruction) := s.study.robustSound

theorem Reconstruction.conditional_sound (s : Reconstruction) (hw : s.registeredWeightsOK = true) :
    s.conditionalSound :=
  s.study.conditional_sound hw

theorem Reconstruction.robust_sound (s : Reconstruction) (hw : s.registeredWeightsOK = true) :
    s.robustSound :=
  s.study.robust_sound hw

#print axioms Reconstruction.conditional_sound
#print axioms Reconstruction.robust_sound
end SciCert.UQ.WindowPosteriorOriginals
